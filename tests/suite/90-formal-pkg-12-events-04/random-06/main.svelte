<script>
	import { log, fire, c0, setC0 } from './lib.js';

	let s0 = $state(undefined);
	let s1 = $state(undefined);
	let s2 = $state(1);
	let s3 = $state(0);
	let d0 = $derived(s3 ? s0 : s1);
	let d1 = $derived(log('d1', s3));
	s0 = 7;
	s1 = 7;
	setC0(function () { return log('v12', d1); });

	export const steps = {
		"(s0 = 7)": () => (s0 = 7),
		"(s1 = 7)": () => (s1 = 7),
		"(s2 = 10)": () => (s2 = 10),
		"fire(3, 'click')": () => fire(3, 'click'),
		"(s0 = function () { return log('v4', d1); })": () => (s0 = function () { return log('v4', d1); }),
		"(s1 = () => log('v5', d1))": () => (s1 = () => log('v5', d1)),
		"(s2 = 11)": () => (s2 = 11),
		"fire(0, 'ping')": () => fire(0, 'ping'),
		"(s0 = 'text')": () => (s0 = 'text'),
		"(s1 = () => log('v6', $effect.tracking()))": () => (s1 = () => log('v6', $effect.tracking())),
		"(s2 = 12)": () => (s2 = 12),
		"fire(3, 'ping')": () => fire(3, 'ping'),
		"(s0 = () => log('v7', $effect.tracking()))": () => (s0 = () => log('v7', $effect.tracking())),
		"(s1 = () => log('v8', undefined))": () => (s1 = () => log('v8', undefined)),
		"(s2 = 13)": () => (s2 = 13),
		"(s0 = () => log('v9', $effect.tracking()))": () => (s0 = () => log('v9', $effect.tracking())),
		"(s2 = 14)": () => (s2 = 14),
		"(s1 = function () { return log('v10', undefined); })": () => (s1 = function () { return log('v10', undefined); }),
		"(s2 = 15)": () => (s2 = 15),
		"fire(2, 'click')": () => fire(2, 'click'),
		"(s1 = null)": () => (s1 = null),
		"(s2 = 16)": () => (s2 = 16),
		"fire(1, 'ping')": () => fire(1, 'ping'),
		"(s0 = function () { return log('v11', s2); })": () => (s0 = function () { return log('v11', s2); }),
		"(s1 = 'text')": () => (s1 = 'text'),
		"(s2 = 17)": () => (s2 = 17),
		"fire(0, 'click')": () => fire(0, 'click')
	};
</script>

<div data-n="0" onclick={log('v1', s2) ? () => log('v2', undefined) : c0} onping={s3 ? d0 : null} onpingcapture={[...[c0]][0]}>
	<div data-n="1" onclick={s0} onping={s1} onpingcapture={[...[c0]][0]}>
		<div data-n="2" onclick={s3 ? d0 : null} onping={log('v3', s2) ? (s2 ? s0 : s1) : (s2 ? s0 : s1)} onpingcapture={s0}></div>
	</div>
</div>
<div data-n="3" {...{}} onpingcapture={s1}></div>
