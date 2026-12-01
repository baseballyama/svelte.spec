<script>
	import Show from './Show.svelte';
	let value = $state('bound');
	const extra = { value: 'spread', other: 'spread' };
</script>

<Show bind:value {...extra} />
