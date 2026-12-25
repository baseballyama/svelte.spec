<script>
	const object = $state({ a: 1 });
	let slow = $state(0);
	let other = $state(0);
	let resolve;

	function load(n) {
		return n === 0 ? 0 : new Promise((fulfil) => (resolve = () => fulfil(n)));
	}

	const shown = $derived(`${other}: ${Object.keys(object)}`);

	function add() {
		slow += 1;
		object.b = 2;
	}
</script>

<i>{await load(slow)}</i>
<p>{shown}</p>
<button onclick={add}>add</button>
<button onclick={() => (other += 1)}>other</button>
<button onclick={() => resolve()}>resolve</button>
