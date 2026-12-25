<script>
	import { on } from 'svelte/events';
	export const listen = (node, type, fn, options) => on(node, type, fn, options);
</script>

<div data-n="a" onclick={() => console.log('a')}>
	<div data-n="b" onclick={() => console.log('b')}>
		<div data-n="c" onclick={() => console.log('c')}>
			<div data-n="d" onclick={() => console.log('d')}>d</div>
		</div>
	</div>
</div>
