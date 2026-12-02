<script>
	import { hydratable, hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	const client = () => globalThis.__ssr18_side === 'client';
	const fn = (label, value) => () => {
		console.log('fn ' + label);
		return client() ? 'client' : value;
	};
	const values = {
		undef: hydratable('undef', fn('undef', undefined)),
		nul: hydratable('nul', fn('nul', null)),
		zero: hydratable('zero', fn('zero', 0)),
		empty: hydratable('', fn('empty-key', '')),
		no: hydratable('no', fn('no', false)),
		nan: hydratable('nan', fn('nan', NaN))
	};
	const again = hydratable('undef', () => 'second');
	export { values, again };
	export const api = { hydrate, unmount, flushSync, Self };
</script>

<p>{String(values.undef)} {values.nul} {values.zero} [{values.empty}] {values.no} {values.nan} {String(again)}</p>
