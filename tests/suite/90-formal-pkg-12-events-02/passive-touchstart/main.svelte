<script>
	import { called, dispatch, fn } from './calls.js';

	export const page = { dispatch, fn };

	let values = $state.raw({
		'c ontouchstart': fn('c', 'prevent')
	});

	let objects = $state.raw({
		d: { ontouchstart: fn('d', 'prevent') },
		e: { ontouchstartcapture: fn('e', 'prevent') }
	});
</script>

<div data-n="a" ontouchstart={function (...args) { called('a', this, args, 'prevent'); }}>a</div>
<div data-n="b" ontouchstartcapture={function (...args) { called('b', this, args, 'prevent'); }}>b</div>
<div data-n="c" ontouchstart={values['c ontouchstart']}>c</div>
<div data-n="d" {...objects.d}>d</div>
<div data-n="e" {...objects.e}>e</div>
