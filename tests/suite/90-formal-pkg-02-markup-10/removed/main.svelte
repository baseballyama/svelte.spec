<script>
	import Page from './Page.svelte';
	const steps = [
		{ o: { title: 'a', class: 'c', style: 'color: red;', hidden: true, href: '#x', disabled: true, 'data-x': 1, role: 'r' } },
		{ o: { title: undefined, class: null, hidden: null, href: undefined, disabled: undefined, role: 'r' } },
		{ o: { title: 'b', class: ['d'], style: 'color: blue;', hidden: 1, disabled: 1, 'data-x': 2, role: null } },
		{ o: {} }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
