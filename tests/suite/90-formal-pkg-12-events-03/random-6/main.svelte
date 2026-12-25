<script>
	import { events, fn, log } from './page.js';

	export const page = events;

	let objects = $state.raw({
		a: {
			onClick: fn('a onClick'),
			oninput: fn('a oninput'),
			onclick: fn('a onclick'),
			on: fn('a on')
		}
	});
</script>

<div data-n="a" {...objects.a}>
	<div data-n="b" onwheel={() => log('b onwheel')} ongotpointercapture={() => log('b ongotpointercapture')} onmy-eventcapture={() => log('b onmy-eventcapture')}>
		<div data-n="c" onmyevent={() => log('c onmyevent')} onmy-event={() => log('c onmy-event')} oninput={() => log('c oninput')} onclick={() => log('c onclick')} onClick={() => log('c onClick')}>
			<div data-n="d" onClickcapture={() => log('d onClickcapture')} onClick={() => log('d onClick')} ongotpointercapturecapture={() => log('d ongotpointercapturecapture')} oninput={() => log('d oninput')} onmyevent={() => log('d onmyevent')}>
				<div data-n="e" onmyevent={() => log('e onmyevent')} onclick={() => log('e onclick')} onclickcapture={() => log('e onclickcapture')} onClick={() => log('e onClick')}>e</div>
			</div>
		</div>
	</div>
</div>
