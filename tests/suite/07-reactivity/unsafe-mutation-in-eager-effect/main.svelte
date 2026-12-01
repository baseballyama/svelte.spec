<script>
	let n = $state(0);
	let other = $state(0);
	$inspect(n).with((type, v) => {
		console.log(type + ' ' + v);
		if (v === 1) other = 5;
	});
</script>

<button onclick={() => {
	try {
		n++;
	} catch (e) {
		console.log('caught ' + e.message.split('\n')[0]);
	}
}}>x</button>
<p>{other}</p>
