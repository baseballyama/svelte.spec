<svelte:options runes />

<script>
	import { M, text, setM, push } from './h.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';

	let v0 = $state('i');
	let v1 = $state(['o']);
	(v0 = text(v0) + text('+'));
	push(v1, 'p');
</script>

{setM(0, text(M[0]) + text('m'))}{v0}{v1}<C1 /><C2 />
