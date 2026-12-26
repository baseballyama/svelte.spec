<svelte:options runes={true} />
<script>
	import { build, probe } from './lib.js';
	const u = build({'@att1': {fn: 'c', ret: {fn: 'undo c'}}, 'data-b': 3});
	let { o } = $props();
</script>

<p data-a={1} {...o} data-b={2}></p>
<b {...o} {...u} {...null}></b>
