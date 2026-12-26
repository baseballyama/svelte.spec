<script>
	import { say, stores, objects } from './data.js';
	const [a] = stores;

</script>

<button onclick={() => { say(() => ++$a); say(() => --$a); say(() => $a++); say(() => $a--); say(() => $a); }}></button>
<button onclick={() => { ($a = NaN); say(() => $a++); say(() => --$a); ($a = -0); say(() => $a++); say(() => --$a); }}></button>
<button onclick={() => { ($a = null); say(() => --$a); ($a = true); say(() => --$a); ($a = undefined); say(() => --$a); }}></button>
