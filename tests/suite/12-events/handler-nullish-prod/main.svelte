<script>
	let maybe = $state(null);
</script>

<div onclickcapture={null} onping={undefined}>
	<button onclick={maybe}>a</button>
</div>
<button class="set" onclick={() => (maybe = () => console.log('now a function'))}>set</button>
<button class="unset" onclick={() => (maybe = undefined)}>unset</button>
