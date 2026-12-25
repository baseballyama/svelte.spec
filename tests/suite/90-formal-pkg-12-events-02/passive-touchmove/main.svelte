<script>
	import { called, dispatch, fn } from './calls.js';

	export const page = { dispatch, fn };

	let values = $state.raw({
		'c ontouchmove': fn('c', 'prevent')
	});

	let objects = $state.raw({
		d: { ontouchmove: fn('d', 'prevent') },
		e: { ontouchmovecapture: fn('e', 'prevent') }
	});
</script>

<div data-n="a" ontouchmove={function (...args) { called('a', this, args, 'prevent'); }}>a</div>
<div data-n="b" ontouchmovecapture={function (...args) { called('b', this, args, 'prevent'); }}>b</div>
<div data-n="c" ontouchmove={values['c ontouchmove']}>c</div>
<div data-n="d" {...objects.d}>d</div>
<div data-n="e" {...objects.e}>e</div>
