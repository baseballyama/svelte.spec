<script>
	let items = $state([{ label: 'x' }, { label: 'y' }]);
	function act(node, value) {
		console.log('called', value);
		return { update: (v) => console.log('update', v) };
	}
	function handler(node, fn) {
		node.addEventListener('click', () => fn());
	}
	let clicked = $state('');
</script>

<button onclick={() => (items[1].label = 'z')}>rename</button>
{#each items as item, i}
	<p use:act={i + ':' + item.label} use:handler={() => (clicked = item.label)}>{item.label}</p>
{/each}
<output>{clicked}</output>
