<script>
	import { log, fire, c0, setC0 } from './lib.js';

	let s0 = $state(undefined);
	let s1 = $state(undefined);
	let s2 = $state(1);
	let s3 = $state(0);
	let d0 = $derived(s3 ? s0 : s1);
	let d1 = $derived(log('d1', s3));
	s0 = 'text';
	s1 = 'text';
	setC0(7);

	export const steps = {
		"(s0 = () => log('v7', undefined))": () => (s0 = () => log('v7', undefined)),
		"(s1 = () => log('v8', $effect.tracking()))": () => (s1 = () => log('v8', $effect.tracking())),
		"(s2 = 10)": () => (s2 = 10),
		"fire(3, 'ping')": () => fire(3, 'ping'),
		"(s0 = () => ((log('v9', undefined), (s2 = 1))))": () => (s0 = () => ((log('v9', undefined), (s2 = 1)))),
		"(s1 = () => log('v10', d1))": () => (s1 = () => log('v10', d1)),
		"(s2 = 11)": () => (s2 = 11),
		"fire(2, 'click')": () => fire(2, 'click'),
		"(s0 = 7)": () => (s0 = 7),
		"(s1 = 7)": () => (s1 = 7),
		"(s2 = 12)": () => (s2 = 12),
		"fire(3, 'click')": () => fire(3, 'click'),
		"(s0 = null)": () => (s0 = null),
		"(s1 = null)": () => (s1 = null),
		"(s2 = 13)": () => (s2 = 13),
		"(s0 = () => log('v11', undefined))": () => (s0 = () => log('v11', undefined)),
		"(s1 = () => log('v12', undefined))": () => (s1 = () => log('v12', undefined)),
		"(s2 = 14)": () => (s2 = 14),
		"fire(0, 'ping')": () => fire(0, 'ping'),
		"(s1 = () => log('v13', $effect.tracking()))": () => (s1 = () => log('v13', $effect.tracking())),
		"(s2 = 15)": () => (s2 = 15),
		"fire(4, 'ping')": () => fire(4, 'ping'),
		"(s0 = undefined)": () => (s0 = undefined),
		"(s2 = 16)": () => (s2 = 16),
		"setC0(null)": () => setC0(null),
		"(s0 = 'text')": () => (s0 = 'text'),
		"(s1 = () => ((log('v14', undefined), (s2 = 1))))": () => (s1 = () => ((log('v14', undefined), (s2 = 1)))),
		"(s2 = 17)": () => (s2 = 17)
	};
</script>

<div data-n="0" onclick={d0} onpingcapture={[...[s0]][0]}>
	<div data-n="1" onclick={log('v1', s2) ? (s2 ? s0 : s1) : () => log('v2', s2)} onpingcapture={log('v3', c0)}>
		<div data-n="2" onping={log('v4', s2) ? d0 : 7} onpingcapture={s0}></div>
	</div>
</div>
<div data-n="3" onclick={c0} onping={d0} onpingcapture={s1}>
	<div data-n="4" onclick={() => ((log('v5', undefined), s3++))} onping={log('v6', s2) ? c0 : s0}></div>
</div>
