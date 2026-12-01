<script>
	let on = $state(true);
</script>

<button onclick={() => (on = !on)}>toggle</button>
<output>{#if   on   }yes{ :else }no{ /if }|{   on ? 1 : 0   }</output>
