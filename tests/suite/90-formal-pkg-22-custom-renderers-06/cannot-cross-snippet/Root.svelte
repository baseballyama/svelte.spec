<script>
	import { enter } from './record.js';
	import E from './E.svelte';
	import EnterDom from './EnterDom.svelte';
	enter("component Root");
</script>
<E failed={fail}><EnterDom what="snippet children of Root" />dom children</E>{#snippet fail()}<EnterDom what="snippet fail of Root" />f{/snippet}
