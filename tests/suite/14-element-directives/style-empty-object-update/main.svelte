<script>
	let v = $state.raw(['q']);
	let w = $state.raw([]);
</script>

<button onclick={() => { v = []; w = ''; }}>empty</button>
<p style:--x={v}></p>
<p style:--x={w}></p>
