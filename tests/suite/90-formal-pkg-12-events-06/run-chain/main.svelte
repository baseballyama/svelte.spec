<script>
	import Middle from './Middle.svelte';
</script>

<Middle onclick={() => { console.log("passed"); }} onping={() => { console.log("ping"); }} />
