<script>
	let attack = $state(`" onload="alert('uhoh')" data-nothing="not important`);
</script>

<button onclick={() => (attack = `" onload="alert('uhoh2')" data-nothing="not important`)}>change</button>
<div style:--css-variable={attack}></div>
