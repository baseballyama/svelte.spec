<script>
	import { fn } from './page.svelte.js';

	const f0 = fn('document onclick');
	const f1 = fn('document onclickcapture');
	const f2 = fn('document onmouseenter');
	const f3 = fn('document onmouseleave');
	const f4 = fn('document onwheel');
	const f5 = fn('document ontouchstartcapture');
	const f6 = fn('document onmyevent');
</script>

<svelte:document
	onclick={f0}
	onclickcapture={f1}
	onmouseenter={f2}
	onmouseleave={f3}
	onwheel={f4}
	ontouchstartcapture={f5}
	onmyevent={f6}
/>
