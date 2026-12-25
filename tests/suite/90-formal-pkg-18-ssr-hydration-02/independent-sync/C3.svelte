<svelte:options runes />

<script>
	import { text, push } from './h.js';

	let v0 = $state('i');
	let v1 = $state(['o']);
	(v0 = text(v0) + text('+'));
	push(v1, 'p');
</script>

{v0}{v1}{(v0 = text(v0) + text('!'))}
