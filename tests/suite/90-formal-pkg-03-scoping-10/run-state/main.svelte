<script module>
	import { state } from './stores.js';
	let count = $state(1);
	class Box {
		value = $state(2);
	}
	const box = new Box();
	export { state };
	function add() {
		count += 10;
		box.value += 10;
	}
</script>

<button onclick={add}>{count}, {box.value}</button>
