<svelte:options runes />
<script>
	import { actions, fail, note } from '../lib.js';
	import Child from './Child.svelte';
</script>

<Child a={note('a', 1)} {@attach fail('attachment')} b={2}><b use:actions.action_12={fail('parameter 12')} {@attach fail('attachment 12')} use:actions.action_12b></b></Child><Child {@attach fail('attachment 2')}>{"c"}</Child>
