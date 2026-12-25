<script module>
	import { element } from './page.js';

	// the setters record each call
	element('f12e03-custom-element-defined', ['onclick', 'onmyevent', 'onclickcapture', 'onfoo', 'onfoocapture', 'label']);
</script>

<script>
	import { events, fn, log } from './page.js';

	export const page = events;

	let values = $state.raw({
		'a onfoocapture': fn('a state'),
		'a label': 'l',
		'a data-x': 'x',
		'b onfoocapture': null,
		'b label': 'l'
	});

	export function set(name, value) {
		values = { ...values, [name]: value };
	}
</script>

<f12e03-custom-element-defined data-n="a" onclick={() => log('a onclick')} onclickcapture={() => log('a onclickcapture')} onmyevent={() => log('a onmyevent')} onfoo={() => log('a onfoo')} onmy-event={() => log('a onmy-event')} onMyEvent={() => log('a onMyEvent')} onfoocapture={values['a onfoocapture']} label={values['a label']} data-x={values['a data-x']}>a</f12e03-custom-element-defined>
<f12e03-custom-element-undefined data-n="b" onclick={() => log('b onclick')} onclickcapture={() => log('b onclickcapture')} onmyevent={() => log('b onmyevent')} onfoo={() => log('b onfoo')} onmy-event={() => log('b onmy-event')} onMyEvent={() => log('b onMyEvent')} onfoocapture={values['b onfoocapture']} label={values['b label']}>b</f12e03-custom-element-undefined>
<f12e03-custom-element-defined data-n="c" onclick={() => log('c onclick')} onclickcapture={() => log('c onclickcapture')} onmyevent={() => log('c onmyevent')} onfoo={() => log('c onfoo')} onmy-event={() => log('c onmy-event')} onMyEvent={() => log('c onMyEvent')}>c</f12e03-custom-element-defined>
