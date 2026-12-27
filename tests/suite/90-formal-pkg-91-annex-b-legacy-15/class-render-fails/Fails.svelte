<svelte:options runes />

<script>
	import { M, text, setM } from './h.js';
	import Fails1 from './Fails1.svelte';
	setM(0, text(M[0]) + text('I'));
</script>

<i>{M[0]}</i><Fails1 />
