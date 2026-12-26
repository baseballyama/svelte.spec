<script>
	import Show from './Show.svelte';
</script>

<Show onclick="text" onfoo={() => { console.log("x"); }} on="" onClick="b" />
<Show onclick={() => {}} onClick="c" />
