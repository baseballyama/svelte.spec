<script>
	import { stopImmediatePropagation, preventDefault } from 'svelte/legacy';
	const handler = stopImmediatePropagation(preventDefault((e) => console.log('handler', e.defaultPrevented)));
</script>

<div id="parent" onclick={() => console.log('parent')} role="presentation">
	<div id="element" onclick={handler} role="presentation"><span>child</span></div>
</div>
