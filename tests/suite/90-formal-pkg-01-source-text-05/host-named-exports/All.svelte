<script module>
	import { item, log, show } from './log.js';
	item('All.svelte', 'module', 0);
	import { value as imported } from './lib.js';
	item('All.svelte', 'module', 1);
	import Plain from './Plain.svelte';
	item('All.svelte', 'module', 2);
	export const total = 42;
	item('All.svelte', 'module', 3);
	export let count = 0;
	item('All.svelte', 'module', 4);
	export function increment(by) { count += by; hidden += 1; return hidden; }
	item('All.svelte', 'module', 5);
	let hidden = 10;
	item('All.svelte', 'module', 6);
	export { hidden as renamed, hidden as 'a name' };
	item('All.svelte', 'module', 7);
	export { imported as viaImport, Plain as Other };
	item('All.svelte', 'module', 8);
	export { value as fromLib, bump as bumpLib } from './lib.js';
	item('All.svelte', 'module', 9);
	export { default as lost } from './lib.js';
	item('All.svelte', 'module', 10);
	export * from './star.js';
	item('All.svelte', 'module', 11);
	export * as lib from './star.js';
</script>

<script>
	item('All.svelte', 'instance', 0);
	let hidden = 'instance';
	item('All.svelte', 'instance', 1);
	let total = 'own';
	item('All.svelte', 'instance', 2);
	export { hidden };
	item('All.svelte', 'instance', 3);
	export function own() { return total; }
</script>

<p>{show('All.svelte', 0, hidden)}</p>
<p>{show('All.svelte', 1, count)}</p>
