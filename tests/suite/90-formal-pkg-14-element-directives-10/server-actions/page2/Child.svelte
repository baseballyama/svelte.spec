<svelte:options runes />
<script>
	import { actions, fail, syms } from '../lib.js';
	const p = $props();
</script>

<div {...p} use:actions.action_13={fail('parameter 13')} {@attach fail('attachment 13')} use:actions.action_13b>{syms(p)}{@render p.children()}</div>
