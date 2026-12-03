<script>
	import { hydratable, hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	try {
		hydratable('s', () => {
			console.log('fn1');
			return () => 1;
		});
		console.log('no throw');
	} catch {
		console.log('threw');
	}
	const v = hydratable('s', () => {
		console.log('fn2');
		return 2;
	});
	export const value = v;
	export const api = { hydrate, unmount, flushSync, Self };
</script>

<p>{v}</p>
