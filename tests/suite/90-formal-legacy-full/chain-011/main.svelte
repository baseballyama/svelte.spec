<script>
	import { stopImmediatePropagation, self } from 'svelte/legacy';
	const handler = stopImmediatePropagation(self(self((e) => console.log('handler', e.defaultPrevented))));
</script>

<div id="parent" onclick={() => console.log('parent')} role="presentation">
	<div id="element" onclick={handler} role="presentation"><span>child</span></div>
</div>
