<script>
	import { log, fire, c0, setC0 } from './lib.js';

	let s0 = $state(undefined);
	let s1 = $state(undefined);
	let s2 = $state(1);
	let s3 = $state(0);
	let d0 = $derived(s3 ? s0 : s1);
	let d1 = $derived(log('d1', s3));
	s0 = () => log('v14', s2);
	s1 = 'text';
	setC0(function () { return log('v15', $effect.tracking()); });

	export const steps = {
		"(s0 = function () { return (log('v3', undefined), s3++); })": () => (s0 = function () { return (log('v3', undefined), s3++); }),
		"(s1 = null)": () => (s1 = null),
		"(s2 = 10)": () => (s2 = 10),
		"fire(1, 'click')": () => fire(1, 'click'),
		"(s0 = 7)": () => (s0 = 7),
		"(s1 = undefined)": () => (s1 = undefined),
		"(s2 = 11)": () => (s2 = 11),
		"setC0(() => log('v4', $effect.tracking()))": () => setC0(() => log('v4', $effect.tracking())),
		"fire(0, 'ping')": () => fire(0, 'ping'),
		"(s0 = () => log('v5', s2))": () => (s0 = () => log('v5', s2)),
		"(s1 = () => log('v6', $effect.tracking()))": () => (s1 = () => log('v6', $effect.tracking())),
		"(s2 = 12)": () => (s2 = 12),
		"fire(1, 'ping')": () => fire(1, 'ping'),
		"(s0 = () => log('v7', undefined))": () => (s0 = () => log('v7', undefined)),
		"(s1 = 'text')": () => (s1 = 'text'),
		"(s2 = 13)": () => (s2 = 13),
		"fire(0, 'click')": () => fire(0, 'click'),
		"(s0 = () => log('v8', d1))": () => (s0 = () => log('v8', d1)),
		"(s1 = () => ((log('v9', undefined), (s2 = 1))))": () => (s1 = () => ((log('v9', undefined), (s2 = 1)))),
		"(s2 = 14)": () => (s2 = 14),
		"(s0 = undefined)": () => (s0 = undefined),
		"(s1 = 7)": () => (s1 = 7),
		"(s2 = 15)": () => (s2 = 15),
		"setC0('text')": () => setC0('text'),
		"(s0 = function () { return log('v10', undefined); })": () => (s0 = function () { return log('v10', undefined); }),
		"(s1 = function () { return log('v11', $effect.tracking()); })": () => (s1 = function () { return log('v11', $effect.tracking()); }),
		"(s2 = 16)": () => (s2 = 16),
		"(s0 = () => log('v12', $effect.tracking()))": () => (s0 = () => log('v12', $effect.tracking())),
		"(s2 = 17)": () => (s2 = 17),
		"setC0(() => log('v13', undefined))": () => setC0(() => log('v13', undefined))
	};
</script>

<div data-n="0" onpingcapture={s1}></div>
<div data-n="1" onclick={s2 ? s0 : s1} onping={log('v1', s2) ? (s3 ? d0 : null) : (s2 ? s0 : s1)} onpingcapture={log('v2', s2) ? c0 : null}></div>
