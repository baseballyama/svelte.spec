import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.forward', 'legacy.let.named-slot', 'legacy.slot.props'],
	description: 'A forwarded slot element can receive slot props of the inner component with let: and pass them on as its own slot props; its fallback uses them when nothing is passed (ported from runtime-legacy/slot-let-forwarding)',
	kind: 'runtime',
	html: '<div><div slot="x">5</div></div><div>5</div>'
});
