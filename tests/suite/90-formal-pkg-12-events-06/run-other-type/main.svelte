<script>
	import Use from './Use.svelte';
</script>

<div id="o" onfoo={() => { console.log("outer"); }}>
	<Use onclick={() => { console.log("passed click"); }} onping={() => { console.log("passed ping"); }} />
</div>
