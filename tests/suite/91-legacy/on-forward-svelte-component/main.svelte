<script>
	import Middle from './Middle.svelte';
</script>

<Middle on:foo={(e) => console.log(e.detail.answer)} />
