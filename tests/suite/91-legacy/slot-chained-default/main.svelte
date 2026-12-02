<script>
	import Outer from './Outer.svelte';
	let text = 'one';
</script>

<Outer>{text}</Outer>
<button on:click={() => (text = 'two')}>x</button>
