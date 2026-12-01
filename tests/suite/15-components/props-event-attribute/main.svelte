<script>
	import Show from './Show.svelte';
</script>

<Show onclick={(v) => console.log(v)} onmouseover={() => console.log('over')} />
