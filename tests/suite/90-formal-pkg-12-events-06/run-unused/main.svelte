<script>
	import Ignore from './Ignore.svelte';
	import None from './None.svelte';
</script>

<div id="a" onclick={() => { console.log("App a"); }}>
	<Ignore onclick={() => { console.log("passed click"); }} onping={() => { console.log("passed ping"); }} onclickcapture={() => { console.log("passed capture"); }} />
	<None onclick={() => { console.log("passed to None"); }} />
</div>
