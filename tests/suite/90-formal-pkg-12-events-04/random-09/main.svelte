<script>
	import { log, fire, c0, setC0 } from './lib.js';

	let s0 = $state(undefined);
	let s1 = $state(undefined);
	let s2 = $state(1);
	let s3 = $state(0);
	let d0 = $derived(s3 ? s0 : s1);
	let d1 = $derived(log('d1', s3));
	s0 = () => log('v9', undefined);
	s1 = () => log('v10', d1);
	setC0(undefined);

	export const steps = {
		"(s0 = undefined)": () => (s0 = undefined),
		"(s1 = null)": () => (s1 = null),
		"(s2 = 10)": () => (s2 = 10),
		"fire(0, 'click')": () => fire(0, 'click'),
		"(s0 = () => ((log('v3', undefined), (s2 = 2))))": () => (s0 = () => ((log('v3', undefined), (s2 = 2)))),
		"(s1 = 'text')": () => (s1 = 'text'),
		"(s2 = 11)": () => (s2 = 11),
		"fire(2, 'click')": () => fire(2, 'click'),
		"(s0 = function () { return log('v4', undefined); })": () => (s0 = function () { return log('v4', undefined); }),
		"(s2 = 12)": () => (s2 = 12),
		"fire(0, 'ping')": () => fire(0, 'ping'),
		"(s1 = 7)": () => (s1 = 7),
		"(s2 = 13)": () => (s2 = 13),
		"fire(4, 'click')": () => fire(4, 'click'),
		"(s0 = () => log('v5', d1))": () => (s0 = () => log('v5', d1)),
		"(s1 = function () { return log('v6', s2); })": () => (s1 = function () { return log('v6', s2); }),
		"(s2 = 14)": () => (s2 = 14),
		"fire(3, 'ping')": () => fire(3, 'ping'),
		"(s0 = 'text')": () => (s0 = 'text'),
		"(s2 = 15)": () => (s2 = 15),
		"(s1 = () => log('v7', undefined))": () => (s1 = () => log('v7', undefined)),
		"(s2 = 16)": () => (s2 = 16),
		"setC0(7)": () => setC0(7),
		"fire(1, 'click')": () => fire(1, 'click'),
		"(s1 = () => ((log('v8', undefined), s3++)))": () => (s1 = () => ((log('v8', undefined), s3++))),
		"(s2 = 17)": () => (s2 = 17),
		"fire(2, 'ping')": () => fire(2, 'ping')
	};
</script>

<div data-n="0" {...{}} onping={log('v1', s1)} onpingcapture={s3 ? d0 : null}>
	<div data-n="1" onclick={7} onping={log('v2', d0)} onpingcapture={s0}>
		<div data-n="2" onclick={s2 ? s0 : s1}></div>
	</div>
</div>
<div data-n="3" onclick={c0} onping={s2 ? s0 : s1} onpingcapture={s2 ? s0 : s1}>
	<div data-n="4" onping={[...[d0]][0]} onpingcapture={s1}></div>
</div>
