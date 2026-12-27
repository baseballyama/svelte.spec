<svelte:options runes />
<script>
	import { actions, fail } from '../lib.js';
</script>

<svelte:window use:actions.action_9={fail('parameter 9')} {@attach fail('attachment 9')} use:actions.action_9b /><svelte:document use:actions.action_10={fail('parameter 10')} {@attach fail('attachment 10')} use:actions.action_10b /><svelte:body use:actions.action_11={fail('parameter 11')} {@attach fail('attachment 11')} use:actions.action_11b /><div></div>
