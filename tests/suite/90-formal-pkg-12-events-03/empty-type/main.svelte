<script>
	import { events, fn, log } from './page.js';

	export const page = events;

	let values = $state.raw({
		'c on': fn('c on')
	});

	let objects = $state.raw({
		b: {
			on: fn('b on'),
			oncapture: fn('b oncapture')
		}
	});
</script>

<div data-n="a" on={() => log('a on')} oncapture={() => log('a oncapture')}>
	<div data-n="b" {...objects.b}>b</div>
	<div data-n="c" on={values['c on']} oncapture={() => log('c oncapture')}>c</div>
	<div data-n="d" on="text">d</div>
</div>
