<script>
	import Middle from './Middle.svelte';
</script>

<Middle on:hello={(e) => console.log(e.detail)} />
