<script>
	let value = $state('red');
	let on = $state(false);
</script>

<button onclick={() => (value = value === 'red' ? null : value === null ? '' : value === '' ? undefined : 'red')}>next</button>
<button onclick={() => (on = !on)}>toggle</button>
<p style:color={value} style:left={null} style:top={undefined} style:right=""></p>
<div style:opacity={on ? 1 : 0}></div>
