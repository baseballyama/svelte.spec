<script>
	import Middle from './Middle.svelte';
</script>

<Middle on:ping={() => console.log('ping')} />
