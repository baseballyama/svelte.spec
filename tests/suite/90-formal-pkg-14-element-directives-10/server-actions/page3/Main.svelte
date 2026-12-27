<svelte:options runes />
<script>
	import { actions, fail } from '../lib.js';
</script>

<div use:actions.action title={fail('title')} {@attach fail('attachment')}></div>
