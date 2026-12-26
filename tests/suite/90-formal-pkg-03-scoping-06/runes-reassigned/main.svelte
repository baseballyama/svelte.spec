<script>
	import { say, stores, objects } from './data.js';
	let a = stores[0];
	function click0() {
		(a = stores[1]);
	}
	function click1() {
		say(() => $a);
	}
</script>

<button onclick={click0}></button>
<button onclick={click1}></button>
{say(() => $a)}
