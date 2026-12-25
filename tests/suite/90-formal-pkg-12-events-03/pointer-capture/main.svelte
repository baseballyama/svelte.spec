<script>
	import { events, fn, log } from './page.js';

	export const page = events;

	let objects = $state.raw({
		b: {
			ongotpointercapture: fn('b ongotpointercapture'),
			ongotpointercapturecapture: fn('b ongotpointercapturecapture'),
			onlostpointercapture: fn('b onlostpointercapture'),
			onlostpointercapturecapture: fn('b onlostpointercapturecapture')
		}
	});
</script>

<div data-n="a" ongotpointercapture={() => log('a ongotpointercapture')} ongotpointercapturecapture={() => log('a ongotpointercapturecapture')} onlostpointercapture={() => log('a onlostpointercapture')} onlostpointercapturecapture={() => log('a onlostpointercapturecapture')}>
	<div data-n="b" {...objects.b}>b</div>
	<div data-n="c" ongotpointercapture={() => log('c ongotpointercapture')} ongotpointercapturecapture={() => log('c ongotpointercapturecapture')} onlostpointercapture={() => log('c onlostpointercapture')} onlostpointercapturecapture={() => log('c onlostpointercapturecapture')}>c</div>
</div>
