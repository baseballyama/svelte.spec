<script>
	import Attribute from './Attribute.svelte';
	import Handler from './Handler.svelte';
	import Other from './Other.svelte';
	import Rest from './Rest.svelte';
</script>

<Attribute onclick={() => { console.log("1"); }} />
<Handler onclick={() => { console.log("2"); }} onping={() => { console.log("2 ping"); }} />
<Other onclick={() => { console.log("3"); }} />
<Rest onclick={() => { console.log("4"); }} onping={() => { console.log("4 ping"); }} onclickcapture={() => { console.log("4 capture"); }} />
