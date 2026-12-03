<script>
	import Middle from './Middle.svelte';
</script>

<Middle on:select={(e) => console.log(e.detail)} />
