<script>
	let _ = 'underscore';
	let __ = 'dollars';
	let event = 'event';
	let e = 'e';
</script>

<button onclick={() => console.log(_, __, event, e)}>x</button>
<p onping={(x) => console.log(x.type, e, event)}></p>
