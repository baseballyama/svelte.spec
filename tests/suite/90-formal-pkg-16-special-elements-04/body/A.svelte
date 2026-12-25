<script>
	import { fn } from './page.svelte.js';

	const f0 = fn('body onclick');
	const f1 = fn('body onclickcapture');
	const f2 = fn('body onmouseenter');
	const f3 = fn('body onmouseleave');
	const f4 = fn('body onwheel');
	const f5 = fn('body ontouchstartcapture');
	const f6 = fn('body onmyevent');
</script>

<svelte:body
	onclick={f0}
	onclickcapture={f1}
	onmouseenter={f2}
	onmouseleave={f3}
	onwheel={f4}
	ontouchstartcapture={f5}
	onmyevent={f6}
/>
