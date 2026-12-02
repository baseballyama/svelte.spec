<script>
	let say = $state((name) => {
		console.log('create hello', name);
		return { handler: () => console.log('hello ' + name) };
	});
	let hof = $state((name) => () => console.log('A' + name));
	const member = $derived({ hof });

	function change() {
		say = (name) => {
			console.log('create bye', name);
			return { handler: () => console.log('bye ' + name) };
		};
		hof = (name) => () => console.log('B' + name);
	}
</script>

<button onclick={say('tama').handler}>tama</button>
<button onclick={member.hof('x')}>member</button>
<button onclick={change}>change</button>
