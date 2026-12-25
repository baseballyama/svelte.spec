<script>
	import { fn } from './page.svelte.js';

	const f0 = fn('window onclick');
	const f1 = fn('window onclickcapture');
	const f2 = fn('window onmouseenter');
	const f3 = fn('window onmouseleave');
	const f4 = fn('window onwheel');
	const f5 = fn('window ontouchstartcapture');
	const f6 = fn('window onmyevent');
</script>

<svelte:window
	onclick={f0}
	onclickcapture={f1}
	onmouseenter={f2}
	onmouseleave={f3}
	onwheel={f4}
	ontouchstartcapture={f5}
	onmyevent={f6}
/>
