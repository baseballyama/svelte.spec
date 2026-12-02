<script>
	let n = $state(0);
	let d = $derived.by(() => {
		if (n === 1) throw 'error';
		return n;
	});
	let e = $derived.by(() => {
		throw 'boom';
	});

	function read(get) {
		try {
			console.log(get());
		} catch (err) {
			console.log('threw ' + err);
		}
	}
</script>

<button
	onclick={() => {
		n++;
		read(() => d);
	}}>increment</button
>
<button
	onclick={() => {
		d = 42;
		read(() => d);
	}}>assign</button
>
<button
	onclick={() => {
		read(() => e);
		e = 'boom';
		read(() => e);
	}}>same</button
>
