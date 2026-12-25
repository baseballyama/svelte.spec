<script>
	import { on } from 'svelte/events';
	export const listen = (node, type, fn, options) => on(node, type, fn, options);
</script>

<div data-n="a" onclick={() => console.log('a')}>
	<div data-n="b" onclick={(e) => { console.log('b'); e.stopPropagation(); }}>
		<div data-n="c" onclick={() => console.log('c')}>c</div>
	</div>
</div>
