<script>
	function make(label) {
		return (node, value) => {
			console.log(label, 'called', value);
			return {
				update: (v) => console.log(label, 'update', v),
				destroy: () => console.log(label, 'destroy')
			};
		};
	}
	let act = $state(make('first'));
	let param = $state(0);
</script>

<button onclick={() => { act = make('second'); param++; }}>change</button>
<div use:act={param}></div>
