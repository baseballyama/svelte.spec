<script>
	import { self, stopPropagation } from 'svelte/legacy';
	const handler = self(stopPropagation((e) => console.log('handler', e.defaultPrevented)));
</script>

<div id="parent" onclick={() => console.log('parent')} role="presentation">
	<div id="element" onclick={handler} role="presentation"><span>child</span></div>
</div>
