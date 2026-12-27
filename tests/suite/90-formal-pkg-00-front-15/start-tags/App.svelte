<script>
	import { log, boom, act } from './helpers.js';

	let o = $state({ title: 'T"&', hidden: true, 'data-n': 1, id: null });
	let on = $state(true);
	let off = $state(false);
</script>

<p title="a{log(1, 2)}&lt;&quot;" hidden={off} id={undefined} lang={''} data-x aria-label="x">1</p><p hidden="x" translate={false}>static</p><p title="x" {...o} data-n={log('n', 2)}>2</p><p class={['a', { b: on, c: off }]} class:d={on} class:a={off}>3</p><p class="k {off}" class:z={on}>4</p><p style="color: red; top: 0" style:color={'blue'} style:--v|important="1" style:left={null}>5</p><button onclick={() => log('click')} use:act transition:act {@attach boom('attached')} disabled={on} use:act={boom(1)}>6</button>
