<script>
	import { hydratable, hydrate, unmount, flushSync, tick } from 'svelte';
	import Self from './main.svelte';
	const env = () => globalThis.__ssr18_side ?? 'server';
	const value = hydratable('environment', () => Promise.resolve({ nested: Promise.resolve({ environment: env() }) }));
	// the string '1' must not be confused with a promise of the serialization
	const data = hydratable('data', () => ({ label: '1', value: Promise.resolve(env()) }));
	export const api = { hydrate, unmount, flushSync, tick, Self };
</script>

<p>{await value.then((r) => r.nested).then((r) => r.environment)}</p>
<p>{data.label} {await data.value}</p>
