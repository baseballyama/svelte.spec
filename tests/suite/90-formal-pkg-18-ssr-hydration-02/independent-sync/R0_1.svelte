<svelte:options runes />

<script>
	import { M } from './h.js';
	import C3 from './C3.svelte';

	let v0 = $state('i');
	let v1 = $state(['o']);
</script>

{M[0]}{v0}<C3 />
