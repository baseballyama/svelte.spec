<script>
	import { on } from 'svelte/events';

	function outer(node) {
		return on(node, 'click', () => console.log('on div'));
	}
	function outerCapture(node) {
		return on(node, 'click', () => console.log('on div capture'), { capture: true });
	}
</script>

<div {@attach outer}>
	<button onclick={() => console.log('button')}>a</button>
	<button onclick={(e) => { e.stopPropagation(); console.log('button stop'); }}>b</button>
</div>
<section {@attach outerCapture}>
	<button onclick={() => console.log('section button')}>c</button>
</section>
